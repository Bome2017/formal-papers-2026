module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGaussianOrlicz
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2609_28336.Basic

import PaperLib.MeasureTheory.Function.OrliczSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Nonparametric Base Distribution Classes (Bounded, Sub-Gaussian, Finite Variance)

This module defines the nonparametric families of probability distributions on `ℝ` studied in
Section 3.1 of Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`):

- `pBd θ a b` and `pBdAll a b`: distributions supported on `[a, b]` with mean `θ`.
- `pSg θ σ` and `pSgAll σ_max`: sub-Gaussian distributions with mean `θ` and `ψ₂`-Orlicz bound
  `∫ exp(((x - θ) / σ)^2) ∂P ≤ 2`.
- `pFv θ σ` and `pFvAll σ_max`: finite-variance distributions with mean `θ` and variance `≤ σ^2`.
- Canonical embeddings `pSg_subset_pFv`, `pBd_subset_pFv`, `normalDist_mem_pSg`,
  `normalDist_mem_pFv`, plus sub-Gaussian MGF bridge `hasSubgaussianMGF_of_mem_pSg` via
  `PaperLib.Probability.Concentration.SubGaussianOrlicz`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

section NonparametricClasses

/-- Distributions `P` on `ℝ` supported on `[a, b]` with mean `θ`:
$\mathcal{P}_{\mathrm{BD}}(\theta, [a, b])$. -/
@[expose] def pBd (θ a b : ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ P (Set.Icc a b)ᶜ = 0 ∧ (∫ x, x ∂P) = θ}

/-- Bounded nonparametric class $\mathcal{P}_{\mathrm{BD}} = \bigcup_{\theta \in [a, b]}
\mathcal{P}_{\mathrm{BD}}(\theta, [a, b])$. -/
@[expose] def pBdAll (a b : ℝ) : Set (Measure ℝ) :=
  ⋃ θ ∈ Set.Icc a b, pBd θ a b

/-- Sub-Gaussian class $\mathcal{P}_{\mathrm{SG}}(\theta, \sigma)$: probability measures `P` on `ℝ`
with mean `θ` and $\mathbb{E}_{X \sim P}[\exp((X - \theta)^2 / \sigma^2)] \le 2$. -/
@[expose] def pSg (θ σ : ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = θ ∧
    Integrable (fun x ↦ Real.exp (((x - θ) / σ) ^ 2)) P ∧
    (∫ x, Real.exp (((x - θ) / σ) ^ 2) ∂P) ≤ 2}

/-- Sub-Gaussian nonparametric class $\mathcal{P}_{\mathrm{SG}} = \bigcup_{\theta \in \mathbb{R}}
\mathcal{P}_{\mathrm{SG}}(\theta, \sigma_{\max})$. -/
@[expose] def pSgAll (σ_max : ℝ) : Set (Measure ℝ) :=
  ⋃ θ : ℝ, pSg θ σ_max

/-- Finite-variance class $\mathcal{P}_{\mathrm{FV}}(\theta, \sigma)$: probability measures `P` on
`ℝ` with `MemLp id 2 P`, mean `θ`, and variance $\int (x - \theta)^2 \,\mathrm{d}P \le \sigma^2$. -/
@[expose] def pFv (θ σ : ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ x, x ∂P) = θ ∧
    (∫ x, (x - θ) ^ 2 ∂P) ≤ σ ^ 2}

/-- Finite-variance nonparametric class $\mathcal{P}_{\mathrm{FV}} = \bigcup_{\theta \in
\mathbb{R}} \mathcal{P}_{\mathrm{FV}}(\theta, \sigma_{\max})$. -/
@[expose] def pFvAll (σ_max : ℝ) : Set (Measure ℝ) :=
  ⋃ θ : ℝ, pFv θ σ_max

lemma pBd_def (θ a b : ℝ) :
    pBd θ a b = {P | IsProbabilityMeasure P ∧ P (Set.Icc a b)ᶜ = 0 ∧ (∫ x, x ∂P) = θ} := rfl

@[simp]
lemma mem_pBd_iff {θ a b : ℝ} {P : Measure ℝ} :
    P ∈ pBd θ a b ↔ IsProbabilityMeasure P ∧ P (Set.Icc a b)ᶜ = 0 ∧ (∫ x, x ∂P) = θ :=
  Iff.rfl

lemma pBdAll_def (a b : ℝ) :
    pBdAll a b = ⋃ θ ∈ Set.Icc a b, pBd θ a b := rfl

@[simp]
lemma mem_pBdAll_iff {a b : ℝ} {P : Measure ℝ} :
    P ∈ pBdAll a b ↔ ∃ θ ∈ Set.Icc a b, P ∈ pBd θ a b := by
  simp only [pBdAll, Set.mem_iUnion, exists_prop]

lemma pSg_def (θ σ : ℝ) :
    pSg θ σ = {P | IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = θ ∧
      Integrable (fun x ↦ Real.exp (((x - θ) / σ) ^ 2)) P ∧
      (∫ x, Real.exp (((x - θ) / σ) ^ 2) ∂P) ≤ 2} := rfl

@[simp]
lemma mem_pSg_iff {θ σ : ℝ} {P : Measure ℝ} :
    P ∈ pSg θ σ ↔ IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = θ ∧
      Integrable (fun x ↦ Real.exp (((x - θ) / σ) ^ 2)) P ∧
      (∫ x, Real.exp (((x - θ) / σ) ^ 2) ∂P) ≤ 2 :=
  Iff.rfl

lemma pSgAll_def (σ_max : ℝ) :
    pSgAll σ_max = ⋃ θ : ℝ, pSg θ σ_max := rfl

@[simp]
lemma mem_pSgAll_iff {σ_max : ℝ} {P : Measure ℝ} :
    P ∈ pSgAll σ_max ↔ ∃ θ : ℝ, P ∈ pSg θ σ_max := by
  simp only [pSgAll, Set.mem_iUnion]

lemma pFv_def (θ σ : ℝ) :
    pFv θ σ = {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ x, x ∂P) = θ ∧
      (∫ x, (x - θ) ^ 2 ∂P) ≤ σ ^ 2} := rfl

@[simp]
lemma mem_pFv_iff {θ σ : ℝ} {P : Measure ℝ} :
    P ∈ pFv θ σ ↔ IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ x, x ∂P) = θ ∧
      (∫ x, (x - θ) ^ 2 ∂P) ≤ σ ^ 2 :=
  Iff.rfl

lemma pFvAll_def (σ_max : ℝ) :
    pFvAll σ_max = ⋃ θ : ℝ, pFv θ σ_max := rfl

@[simp]
lemma mem_pFvAll_iff {σ_max : ℝ} {P : Measure ℝ} :
    P ∈ pFvAll σ_max ↔ ∃ θ : ℝ, P ∈ pFv θ σ_max := by
  simp only [pFvAll, Set.mem_iUnion]

lemma mem_pBd_mean_mem_Icc {θ a b : ℝ} {P : Measure ℝ} (hP : P ∈ pBd θ a b) :
    θ ∈ Set.Icc a b := by
  rcases hP with ⟨hprob, hsupp, hmean⟩
  have hae : ∀ᵐ x ∂P, x ∈ Set.Icc a b := by
    rw [ae_iff]; exact hsupp
  have hint : Integrable id P :=
    Integrable.of_mem_Icc a b (measurable_id.aemeasurable) hae
  rw [← hmean]
  refine ⟨?_, ?_⟩
  · have h1 := integral_mono_ae (integrable_const a) hint (hae.mono fun x hx ↦ hx.1)
    simpa [integral_const, probReal_univ] using h1
  · have h2 := integral_mono_ae hint (integrable_const b) (hae.mono fun x hx ↦ hx.2)
    simpa [integral_const, probReal_univ] using h2

lemma pBd_memLp {θ a b : ℝ} {P : Measure ℝ} (hP : P ∈ pBd θ a b) : MemLp id 2 P := by
  rcases hP with ⟨hprob, hsupp, -⟩
  have hae : ∀ᵐ x ∂P, x ∈ Set.Icc a b := by
    rw [ae_iff]; exact hsupp
  refine MemLp.of_bound aestronglyMeasurable_id (max |a| |b|) (hae.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_le, id_eq]
  constructor
  · have : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
    linarith [hx.1, neg_abs_le a]
  · have : |b| ≤ max |a| |b| := le_max_right _ _
    linarith [hx.2, le_abs_self b]

lemma pBd_subset_pFv {θ a b : ℝ} : pBd θ a b ⊆ pFv θ (b - a) := by
  intro P hP
  have hmemLp : MemLp id 2 P := pBd_memLp hP
  rcases hP with ⟨hprob, hsupp, hmean⟩
  refine ⟨hprob, hmemLp, hmean, ?_⟩
  have hθ : θ ∈ Set.Icc a b := mem_pBd_mean_mem_Icc ⟨hprob, hsupp, hmean⟩
  have hae : ∀ᵐ x ∂P, x ∈ Set.Icc a b := by
    rw [ae_iff]; exact hsupp
  have hint_sq : Integrable (fun x : ℝ ↦ (x - θ) ^ 2) P := by
    have hsub : MemLp (fun x : ℝ ↦ x - θ) 2 P := hmemLp.sub (memLp_const θ)
    rw [memLp_two_iff_integrable_sq hsub.aestronglyMeasurable] at hsub
    simpa [Real.norm_eq_abs, sq_abs] using hsub
  have hle : (fun x : ℝ ↦ (x - θ) ^ 2) ≤ᵐ[P] fun _ ↦ (b - a) ^ 2 := by
    refine hae.mono fun x hx ↦ ?_
    have habs : |x - θ| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hθ.2], by linarith [hx.2, hθ.1]⟩
    calc (x - θ) ^ 2 = |x - θ| ^ 2 := (sq_abs _).symm
      _ ≤ (b - a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc ∫ x, (x - θ) ^ 2 ∂P
      ≤ ∫ _, (b - a) ^ 2 ∂P := integral_mono_ae hint_sq (integrable_const _) hle
    _ = (b - a) ^ 2 := by simp [probReal_univ]

lemma pSg_mono_scale {θ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) :
    pSg θ σ₁ ⊆ pSg θ σ₂ := by
  intro P ⟨hprob, hint, hmean, horlicz, hle2⟩
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hle
  have hpt : ∀ x : ℝ, Real.exp (((x - θ) / σ₂) ^ 2) ≤ Real.exp (((x - θ) / σ₁) ^ 2) := fun x ↦ by
    refine Real.exp_le_exp.mpr ?_
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hσ₁ 2)
      (pow_le_pow_left₀ hσ₁.le hle 2)
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (((x - θ) / σ₂) ^ 2)) :=
    (((measurable_id.sub_const θ).div_const σ₂).pow_const 2).exp
  have horlicz2 : Integrable (fun x ↦ Real.exp (((x - θ) / σ₂) ^ 2)) P :=
    horlicz.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hpt x))
  refine ⟨hprob, hint, hmean, horlicz2, ?_⟩
  exact (integral_mono horlicz2 horlicz hpt).trans hle2

lemma pFv_mono_scale {θ σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hle : σ₁ ≤ σ₂) :
    pFv θ σ₁ ⊆ pFv θ σ₂ := by
  intro P ⟨hprob, hmemLp, hmean, hvar⟩
  refine ⟨hprob, hmemLp, hmean, hvar.trans (pow_le_pow_left₀ hσ₁ hle 2)⟩

lemma pSg_subset_pFv {θ σ : ℝ} (hσ : 0 < σ) : pSg θ σ ⊆ pFv θ σ := by
  intro P ⟨hprob, hint, hmean, horlicz, hle2⟩
  have hpt_exp : ∀ x : ℝ, ((x - θ) / σ) ^ 2 ≤ Real.exp (((x - θ) / σ) ^ 2) - 1 := fun x ↦ by
    linarith [Real.add_one_le_exp (((x - θ) / σ) ^ 2)]
  have hpt_sq : ∀ x : ℝ, (x - θ) ^ 2 ≤ σ ^ 2 * Real.exp (((x - θ) / σ) ^ 2) := fun x ↦ by
    have h1 : ((x - θ) / σ) ^ 2 ≤ Real.exp (((x - θ) / σ) ^ 2) :=
      (hpt_exp x).trans (by linarith)
    rw [div_pow, div_le_iff₀ (pow_pos hσ 2)] at h1
    simpa [div_pow, mul_comm] using h1
  have hmeas_sub : Measurable (fun x : ℝ ↦ x - θ) := measurable_id.sub_const θ
  have hint_sub2 : Integrable (fun x : ℝ ↦ (x - θ) ^ 2) P :=
    (horlicz.const_mul (σ ^ 2)).mono' (hmeas_sub.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq x)
  have hmemLp_sub : MemLp (fun x : ℝ ↦ x - θ) 2 P := by
    rw [memLp_two_iff_integrable_sq hmeas_sub.aestronglyMeasurable]
    simpa [Real.norm_eq_abs, sq_abs] using hint_sub2
  have hmemLp : MemLp id 2 P := by
    have hid : (id : ℝ → ℝ) = (fun x ↦ x - θ) + (fun _ ↦ θ) := by ext x; simp
    rw [hid]
    exact hmemLp_sub.add (memLp_const θ)
  have hvar : ∫ x, (x - θ) ^ 2 ∂P ≤ σ ^ 2 := by
    have hint_div : Integrable (fun x : ℝ ↦ ((x - θ) / σ) ^ 2) P := by
      simp_rw [div_pow]
      exact hint_sub2.div_const (σ ^ 2)
    have h1 : ∫ x, ((x - θ) / σ) ^ 2 ∂P ≤ ∫ x, (Real.exp (((x - θ) / σ) ^ 2) - 1) ∂P :=
      integral_mono hint_div (horlicz.sub (integrable_const 1)) hpt_exp
    have h2 : ∫ x, (Real.exp (((x - θ) / σ) ^ 2) - 1) ∂P =
        (∫ x, Real.exp (((x - θ) / σ) ^ 2) ∂P) - 1 := by
      rw [integral_sub horlicz (integrable_const 1)]
      simp [probReal_univ]
    have h3 : ∫ x, ((x - θ) / σ) ^ 2 ∂P = (∫ x, (x - θ) ^ 2 ∂P) / σ ^ 2 := by
      simp_rw [div_pow, integral_div]
    rw [h3, h2] at h1
    exact (div_le_one (pow_pos hσ 2)).mp (by linarith)
  exact ⟨hprob, hmemLp, hmean, hvar⟩

lemma pSgAll_subset_pFvAll {σ_max : ℝ} (hσ : 0 < σ_max) : pSgAll σ_max ⊆ pFvAll σ_max := by
  intro P hP
  rw [mem_pSgAll_iff] at hP
  rcases hP with ⟨θ, hPθ⟩
  exact mem_pFvAll_iff.mpr ⟨θ, pSg_subset_pFv hσ hPθ⟩

lemma hasSubgaussianMGF_of_mem_pSg {θ σ : ℝ} (hσ : 0 < σ) {P : Measure ℝ} (hP : P ∈ pSg θ σ) :
    HasSubgaussianMGF (fun x : ℝ ↦ x - θ)
      ⟨Real.log 2 * σ ^ 2, mul_nonneg (Real.log_nonneg one_le_two) (sq_nonneg σ)⟩ P := by
  rcases hP with ⟨hprob, hint, hmean, horlicz, hle2⟩
  have hmean0 : ∫ x, x - θ ∂P = 0 := by
    have hint_id : Integrable (fun x : ℝ ↦ x) P := hint
    rw [integral_sub hint_id (integrable_const θ)]
    simpa [integral_const, probReal_univ] using sub_eq_zero.mpr hmean
  exact hasSubgaussianMGF_of_integral_exp_sq_div_le_two hσ (measurable_id.sub_const θ).aemeasurable
    hmean0 horlicz hle2

lemma normalDist_mem_pFv (θ σ : ℝ) : normalDist θ σ ∈ pFv θ σ := by
  rw [normalDist_def, mem_pFv_iff]
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  refine ⟨ProbabilityTheory.instIsProbabilityMeasureGaussianReal θ v,
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top, integral_id_gaussianReal, ?_⟩
  have hvar : Var[id; gaussianReal θ v] = (v : ℝ) := variance_id_gaussianReal
  have hvar_eq : (v : ℝ) = σ ^ 2 := rfl
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq, integral_id_gaussianReal] at hvar
  exact le_of_eq (hvar.trans hvar_eq)

lemma normalDist_mem_pSg (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) : normalDist θ (σ / 2) ∈ pSg θ σ := by
  rw [normalDist_def, mem_pSg_iff]
  let s : ℝ := σ / 2
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 (half_pos hσ).ne')
  have hv_val : (v : ℝ) = σ ^ 2 / 4 := by
    change (σ / 2) ^ 2 = σ ^ 2 / 4
    ring
  have hint : Integrable id (gaussianReal θ v) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable one_le_two
  have hmean : ∫ x, x ∂gaussianReal θ v = θ := integral_id_gaussianReal
  have hmap_sub : (gaussianReal θ v).map (fun x ↦ x - θ) = gaussianReal 0 v := by
    simpa [sub_self] using gaussianReal_map_sub_const (μ := θ) (v := v) θ
  let b : ℝ := 1 / σ ^ 2
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hint_g : Integrable (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb_pos
  have hint_fn : (fun y : ℝ ↦ gaussianPDFReal 0 v y * Real.exp ((y / σ) ^ 2)) =
      fun y : ℝ ↦ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-b * y ^ 2) := by
    ext y
    rw [gaussianPDFReal_def]
    simp only [sub_zero, hv_val]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [b]
    field_simp [hσ.ne']
    ring
  have hint_exp0_smul :
      Integrable (fun y : ℝ ↦ gaussianPDFReal 0 v y * Real.exp ((y / σ) ^ 2)) := by
    rw [hint_fn]
    exact hint_g.const_mul _
  have hint_exp0 : Integrable (fun y : ℝ ↦ Real.exp ((y / σ) ^ 2)) (gaussianReal 0 v) := by
    rw [gaussianReal_of_var_ne_zero 0 hv,
      integrable_withDensity_iff (measurable_gaussianPDF 0 v)
        (ae_of_all _ fun x ↦ gaussianPDF_lt_top)]
    refine hint_exp0_smul.congr (ae_of_all _ fun y ↦ ?_)
    simp only [toReal_gaussianPDF, mul_comm]
  have heq_sub : (fun x : ℝ ↦ Real.exp (((x - θ) / σ) ^ 2)) =
      (fun y : ℝ ↦ Real.exp ((y / σ) ^ 2)) ∘ (fun x ↦ x - θ) := rfl
  have hint_exp : Integrable (fun x ↦ Real.exp (((x - θ) / σ) ^ 2)) (gaussianReal θ v) := by
    rw [heq_sub, ← integrable_map_measure]
    · rwa [hmap_sub]
    · exact ((measurable_id.div_const σ).pow_const 2 |>.exp).aestronglyMeasurable
    · exact (measurable_id.sub_const θ).aemeasurable
  refine ⟨ProbabilityTheory.instIsProbabilityMeasureGaussianReal θ v, hint, hmean, hint_exp, ?_⟩
  have hint_eq : ∫ x, Real.exp (((x - θ) / σ) ^ 2) ∂gaussianReal θ v =
      ∫ y, Real.exp ((y / σ) ^ 2) ∂gaussianReal 0 v := by
    have hf_ae : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp ((y / σ) ^ 2))
        ((gaussianReal θ v).map (fun x ↦ x - θ)) :=
      ((measurable_id.div_const σ).pow_const 2 |>.exp).aestronglyMeasurable
    have hmap_int := integral_map (measurable_id.sub_const θ).aemeasurable hf_ae
    simpa [hmap_sub] using hmap_int.symm
  rw [hint_eq, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, hint_fn, integral_const_mul, integral_gaussian b]
  have hval : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.sqrt (Real.pi / b) = Real.sqrt 2 := by
    rw [hv_val]
    have h1 : Real.pi / b = Real.pi * σ ^ 2 := by dsimp [b]; field_simp [hσ.ne']
    have h2 : 2 * Real.pi * (σ ^ 2 / 4) = (Real.pi * σ ^ 2) / 2 := by ring
    rw [h1, h2, Real.sqrt_div (by positivity), inv_div]
    field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
  rw [hval]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩

end NonparametricClasses

end Papers.arxiv_2609_28336
