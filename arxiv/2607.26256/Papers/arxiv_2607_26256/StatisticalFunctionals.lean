module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Cira E G Otiniano, Carolyne
   Brito, Enzo Brasil, "Conditional copula representations and extremal bounds for multivariate
   statistical functionals", arXiv:2607.26256, https://arxiv.org/abs/2607.26256. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import PaperLib.Statistics.Dependence.Concordance.Spearman
public import Papers.arxiv_2607_26256.ConditionalRepresentation

/-!
# Conditional Copula Representations of Statistical Functionals (Tables 1–5)

This module formalizes all conditional copula integrand identities in Tables 1–5 and the
tail-dependence Remark of Section 2 (`\label{sect:2}`, lines 293–807) of `arXiv:2607.26256`
(*Conditional copula representations and extremal bounds for multivariate statistical functionals*)
under standard Lean axioms:

* **Table 1 (`\label{Table-1}`, lines 293–391 — Moment-based statistics)**: `𝔼[XY]`, `Cov(X, Y)`,
  `𝔼[X/Y]`, `𝔼[X/(X+Y)]`, `𝔼[Y/(X+Y)]`, `𝔼|X-Y|`, and `𝔼|X-Y|^r`.
* **Table 2 (`\label{Table-2}`, lines 394–503 — Probability-based statistics)**: `ℙ(X ≤ Y)`,
  `ℙ(X+Y ≤ t)`, `ℙ(X-Y ≤ t)`, `ℙ(X ≤ s, Y ≤ t)`, `ℙ(XY ≤ t)`, the corrected `ℙ(X/Y ≤ t)`
  formula, and `ℙ(X/(X+Y) ≤ t)` via survival copula/marginal.
* **Table 3 (`\label{Table-3}`, lines 508–592 — Dependence and inequality measures)**: Spearman's
  `ρ_s`, Kendall's `τ`, `Cov(X, F₂(Y))`, Gini correlation `Γ_{X,Y}`, and bivariate Gini index
  `G(X, Y)`.
* **Tail-dependence Remark (lines 594–616)**: lower and upper tail dependence quotients
  `C.lowerTailQuotient q` and `C.upperTailQuotient q` expressed via
  `∫ u in (0 : ℝ)..q, C.condCdf u q` using `IsCopulaKernel.integral_eq`.
* **Table 4 (`\label{Table-4}`, lines 620–685 — Entropy and information measures)**: Shannon
  entropy `H(X)`, joint Shannon entropy `H(X, Y)`, and mutual information `I(X, Y)`.
* **Table 5 (`\label{Table-5}`, lines 692–807 — Trivariate statistical functionals)**: `max{x,y,z}`,
  `min{x,y,z}`, `max{x,y,z} - min{x,y,z}`, `|x-y| + |x-z| + |y-z|`, `𝟙_{x < y < z}`, `xyz`,
  and `(x^p + y^p + z^p)^(1/p)` specialized via `multivariateCondIntegrand` (`m = 2`).

## Main declarations

* `Papers.«arxiv-2607.26256».bivariateCondIntegrand_mul`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_cov`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_div`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_div_add_left`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_div_add_right`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_abs_sub`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_abs_sub_rpow`: Table 1 identities.
* `Papers.«arxiv-2607.26256».bivariateCondIntegrand_prob_le`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_prob_add_le`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_prob_sub_le`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_prob_le_and_le`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_prob_mul_le`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_prob_div_le`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_prob_div_add_le`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_prob_div_add_le_survival`: Table 2 identities.
* `Papers.«arxiv-2607.26256».bivariateCondIntegrand_spearmanRho`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_kendallTau`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_cov_cdf`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_giniCorrelation`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_bivariateGini`: Table 3 identities.
* `Papers.«arxiv-2607.26256».lowerTailQuotient_eq_integral_condCdf`,
  `Papers.«arxiv-2607.26256».upperTailQuotient_eq_integral_condCdf`: tail-dependence Remark.
* `Papers.«arxiv-2607.26256».bivariateCondIntegrand_shannonEntropy`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_jointShannonEntropy`,
  `Papers.«arxiv-2607.26256».bivariateCondIntegrand_mutualInformation`: Table 4 identities.
* `Papers.«arxiv-2607.26256».trivariateCondLaw`,
  `Papers.«arxiv-2607.26256».trivariateCondIntegrand_max`,
  `Papers.«arxiv-2607.26256».trivariateCondIntegrand_min`,
  `Papers.«arxiv-2607.26256».trivariateCondIntegrand_range`,
  `Papers.«arxiv-2607.26256».trivariateCondIntegrand_pairwise_abs_diff`,
  `Papers.«arxiv-2607.26256».trivariateCondIntegrand_ordering_prob`,
  `Papers.«arxiv-2607.26256».trivariateCondIntegrand_prod`,
  `Papers.«arxiv-2607.26256».trivariateCondIntegrand_lp_norm`: Table 5 identities.

## Source correspondence

* Section 2 (`\label{sect:2}`), Table 1 (`\label{Table-1}`, lines 293–391):
  `bivariateCondIntegrand_mul` through `bivariateCondIntegrand_abs_sub_rpow`.
* Section 2 (`\label{sect:2}`), Table 2 (`\label{Table-2}`, lines 394–503):
  `bivariateCondIntegrand_prob_le` through `bivariateCondIntegrand_prob_div_add_le_survival`.
* Section 2 (`\label{sect:2}`), Table 3 (`\label{Table-3}`, lines 508–592):
  `bivariateCondIntegrand_spearmanRho` through `bivariateCondIntegrand_bivariateGini`.
* Section 2 (`\label{sect:2}`), Remark (lines 594–616):
  `lowerTailQuotient_eq_integral_condCdf`, `upperTailQuotient_eq_integral_condCdf`,
  `hasLowerTailDep_iff_tendsto_integral_condCdf`, `hasUpperTailDep_iff_tendsto_integral_condCdf`.
* Section 2 (`\label{sect:2}`), Table 4 (`\label{Table-4}`, lines 620–685):
  `bivariateCondIntegrand_shannonEntropy`, `bivariateCondIntegrand_jointShannonEntropy`,
  `bivariateCondIntegrand_mutualInformation`.
* Section 2 (`\label{sect:2}`), Table 5 (`\label{Table-5}`, lines 692–807):
  `trivariateCondLaw` and `trivariateCondIntegrand_max` through `trivariateCondIntegrand_lp_norm`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2607_26256

private lemma integral_quantile_zero_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ v in (0 : ℝ)..1, μ.quantile v) = ∫ x, x ∂μ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    Measure.setIntegral_quantile_eq_integral]

private lemma intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ t, ‖f t‖ ≤ C) : IntervalIntegrable f volume 0 1 :=
  IntegrableOn.intervalIntegrable
    ((integrableOn_const (hs := by simp)).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hC))

private lemma intervalIntegrable_condQuantile (C : Copula) (u : ℝ) :
    IntervalIntegrable (C.condQuantile u) volume 0 1 := by
  refine intervalIntegrable_of_bounded
    (C.measurable_condQuantile.comp (measurable_const.prodMk measurable_id)) 1 fun t ↦ ?_
  have hm := unitQuantile_mem_Icc (C.isUnitCdf_condCdf u) t
  rw [Copula.condQuantile_def, Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact hm.2

private lemma integral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 → f t = g t) :
    (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne, h] with t ht1 ht_eq ht
  rw [uIoc_of_le zero_le_one] at ht
  exact ht_eq ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩

private lemma integral_congr_Ioo {f g : ℝ → ℝ} (h : EqOn f g (Set.Ioo 0 1)) :
    (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, g t :=
  integral_congr_ae_Ioo (Filter.Eventually.of_forall fun _ ht ↦ h ht)

private lemma integral_zero_one_ite_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ t in (0 : ℝ)..1, if t ≤ c then (1 : ℝ) else 0) = c := by
  have heq : (fun t : ℝ ↦ if t ≤ c then (1 : ℝ) else 0) =
      (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t; simp [Set.indicator]
  rw [heq, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Iic,
    smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic c ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) c := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hc1⟩⟩
  rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc0]

private lemma integral_zero_one_ite_not_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ t in (0 : ℝ)..1, if ¬ (t ≤ c) then (1 : ℝ) else 0) = 1 - c := by
  have heq : (fun t : ℝ ↦ if ¬ (t ≤ c) then (1 : ℝ) else 0) =
      fun t ↦ (1 : ℝ) - (if t ≤ c then (1 : ℝ) else 0) := by
    ext t; split_ifs <;> ring
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hind : (fun t : ℝ ↦ if t ≤ c then (1 : ℝ) else 0) =
      (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t; simp [Set.indicator]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ if t ≤ c then (1 : ℝ) else 0) volume 0 1 := by
    rw [hind]
    refine intervalIntegrable_of_bounded
      ((measurable_indicator_const_iff 1).mpr measurableSet_Iic) 1 fun t ↦ ?_
    simp only [Set.indicator]
    split_ifs <;> norm_num
  rw [heq, intervalIntegral.integral_sub hint1 hint2]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  rw [integral_zero_one_ite_le hc0 hc1]

private lemma condCdf_zero_of_continuous {C : Copula} {u : ℝ} (hC : Continuous (C.condCdf u)) :
    C.condCdf u 0 = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ C.condCdf u (-(1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (C.condCdf u 0)) := by
    have ht : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    exact hC.continuousAt.tendsto.comp ht
  have hzero : (fun n : ℕ ↦ C.condCdf u (-(1 / ((n : ℝ) + 1)))) = fun _ ↦ 0 := by
    ext n; exact C.condCdf_of_neg u (neg_lt_zero.mpr (by positivity))
  rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma condQuantile_mem_Ioo_of_continuous {C : Copula} {u t : ℝ}
    (hC : Continuous (C.condCdf u)) (ht0 : 0 < t) (ht1 : t < 1) :
    C.condQuantile u t ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rw [Copula.condQuantile_def,
      unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) ht0 ht1.le 0,
      condCdf_zero_of_continuous hC] at hle
    linarith
  · have hopen : IsOpen {x : ℝ | t < C.condCdf u x} := isOpen_lt continuous_const hC
    have h1mem : (1 : ℝ) ∈ {x : ℝ | t < C.condCdf u x} := by
      simpa [C.condCdf_one u] using ht1
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hopen 1 h1mem
    let w : ℝ := max 0 (1 - δ / 2)
    have hw1 : w < 1 := max_lt zero_lt_one (by linarith)
    have hwmem : w ∈ {x : ℝ | t < C.condCdf u x} := by
      refine hδ (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : 1 - δ / 2 ≤ w := le_max_right _ _
        linarith
      · linarith
    have hle : C.condQuantile u t ≤ w := by
      rw [Copula.condQuantile_def,
        unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) ht0 ht1.le w]
      exact hwmem.le
    exact hle.trans_lt hw1

private lemma strictMonoOn_condQuantile_of_continuous {C : Copula} {u : ℝ}
    (hC_cont : Continuous (C.condCdf u)) :
    StrictMonoOn (C.condQuantile u) (Set.Ioo 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h12
  by_contra hle; push Not at hle
  have h1 : t₂ ≤ C.condCdf u (C.condQuantile u t₂) := by
    rw [Copula.condQuantile_def]
    exact le_apply_unitQuantile (C.isUnitCdf_condCdf u) ht₂.2.le
  have h2 : C.condCdf u (C.condQuantile u t₂) ≤ C.condCdf u (C.condQuantile u t₁) :=
    (C.isUnitCdf_condCdf u).monotone hle
  have h3 : C.condCdf u (C.condQuantile u t₁) ≤ t₁ := by
    have hmem := condQuantile_mem_Ioo_of_continuous hC_cont ht₁.1 ht₁.2
    by_contra hgt; push Not at hgt
    have hcont_lt : IsOpen {x : ℝ | t₁ < C.condCdf u x} := isOpen_lt continuous_const hC_cont
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hcont_lt (C.condQuantile u t₁) hgt
    let w : ℝ := max 0 (C.condQuantile u t₁ - δ / 2)
    have hw_lt : w < C.condQuantile u t₁ := max_lt hmem.1 (by linarith)
    have hw_mem : w ∈ {x : ℝ | t₁ < C.condCdf u x} := by
      refine hδ (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : C.condQuantile u t₁ - δ / 2 ≤ w := le_max_right _ _
        linarith
      · linarith
    have hw_ge : C.condQuantile u t₁ ≤ w := by
      rw [Copula.condQuantile_def,
        unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) ht₁.1 ht₁.2.le w]
      exact hw_mem.le
    linarith
  linarith

private lemma ae_le_quantile_condQuantile_iff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {C : Copula} {u : ℝ} (hC_cont : Continuous (C.condCdf u)) (a : ℝ) :
    ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      (a ≤ ν.quantile (C.condQuantile u t) ↔ ¬ (t ≤ C.condCdf u (cdf ν a))) := by
  have hsub : Set.Subsingleton {t ∈ Set.Ioo (0 : ℝ) 1 | ν.quantile (C.condQuantile u t) = a} := by
    intro t₁ ht₁ t₂ ht₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hw1 := condQuantile_mem_Ioo_of_continuous hC_cont ht₁.1.1 ht₁.1.2
      have hw2 := condQuantile_mem_Ioo_of_continuous hC_cont ht₂.1.1 ht₂.1.2
      have hq := strictMonoOn_condQuantile_of_continuous hC_cont ht₁.1 ht₂.1 h12
      have hν := Measure.strictMonoOn_quantile_of_noAtoms ν hw1 hw2 hq
      linarith [ht₁.2, ht₂.2]
    · have hw1 := condQuantile_mem_Ioo_of_continuous hC_cont ht₁.1.1 ht₁.1.2
      have hw2 := condQuantile_mem_Ioo_of_continuous hC_cont ht₂.1.1 ht₂.1.2
      have hq := strictMonoOn_condQuantile_of_continuous hC_cont ht₂.1 ht₁.1 h21
      have hν := Measure.strictMonoOn_quantile_of_noAtoms ν hw2 hw1 hq
      linarith [ht₁.2, ht₂.2]
  have hnull : volume {t ∈ Set.Ioo (0 : ℝ) 1 | ν.quantile (C.condQuantile u t) = a} = 0 :=
    hsub.measure_zero volume
  have hae : ∀ᵐ t ∂volume, ¬ (t ∈ Set.Ioo (0 : ℝ) 1 ∧ ν.quantile (C.condQuantile u t) = a) := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  filter_upwards [hae] with t ht_not ht
  have hw := condQuantile_mem_Ioo_of_continuous hC_cont ht.1 ht.2
  have hne : ν.quantile (C.condQuantile u t) ≠ a := fun heq ↦ ht_not ⟨ht, heq⟩
  rw [le_iff_lt_or_eq, or_iff_left hne.symm, Measure.lt_quantile_iff ν hw.1 hw.2,
    ← not_le, Copula.condQuantile_def,
    unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) ht.1 ht.2.le]

/-! ### 1. Table 1 (`Table-1`, lines 293–391): Moment-Based Statistics -/

/-- General bridge expressing `bivariateCondIntegrand` via `condCopulaExpectation`. -/
theorem bivariateCondIntegrand_eq_condCopulaExpectation (μ ν : Measure ℝ)
    (g : ℝ × ℝ → ℝ) (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν g C u =
      condCopulaExpectation C u (fun v ↦ g (μ.quantile u, ν.quantile v)) := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]

/-- **Table 1 Row 1 (`𝔼[XY]`)**:
`h_g(u) = F₁⁻¹(u) ∫₀¹ F₂⁻¹(v) dC_{2|1}(v | u)`. -/
theorem bivariateCondIntegrand_mul (μ ν : Measure ℝ) (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν (fun p ↦ p.1 * p.2) C u =
      μ.quantile u * condCopulaExpectation C u ν.quantile := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]
  exact intervalIntegral.integral_const_mul _ _

/-- **Table 1 Row 2 (`Cov(X, Y)`)**:
`h_g(u) = F₁⁻¹(u) ∫₀¹ F₂⁻¹(v) dC_{2|1}(v | u) - (∫₀¹ F₁⁻¹(v) dv)(∫₀¹ F₂⁻¹(v) dv)`. -/
theorem bivariateCondIntegrand_cov (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (C : Copula) (u : ℝ)
    (h_int : IntervalIntegrable (fun t ↦ ν.quantile (C.condQuantile u t)) volume 0 1) :
    bivariateCondIntegrand μ ν
        (fun p ↦ p.1 * p.2 - (∫ x, x ∂μ) * (∫ y, y ∂ν)) C u =
      μ.quantile u * condCopulaExpectation C u ν.quantile -
        (∫ v in (0 : ℝ)..1, μ.quantile v) * (∫ v in (0 : ℝ)..1, ν.quantile v) := by
  rw [bivariateCondIntegrand_def, intervalIntegral.integral_sub (h_int.const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, condCopulaExpectation_def,
    integral_quantile_zero_one]

/-- **Table 1 Row 3 (`𝔼[X / Y]`)**:
`h_g(u) = F₁⁻¹(u) ∫₀¹ (1 / F₂⁻¹(v)) dC_{2|1}(v | u)`. -/
theorem bivariateCondIntegrand_div (μ ν : Measure ℝ) (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν (fun p ↦ p.1 / p.2) C u =
      μ.quantile u * condCopulaExpectation C u (fun v ↦ (ν.quantile v)⁻¹) := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]
  simp_rw [div_eq_mul_inv]
  exact intervalIntegral.integral_const_mul _ _

/-- **Table 1 Row 4 (`𝔼[X / (X + Y)]`)**:
`h_g(u) = ∫₀¹ (F₁⁻¹(u) / (F₁⁻¹(u) + F₂⁻¹(v))) dC_{2|1}(v | u)`. -/
theorem bivariateCondIntegrand_div_add_left (μ ν : Measure ℝ) (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν (fun p ↦ p.1 / (p.1 + p.2)) C u =
      condCopulaExpectation C u (fun v ↦ μ.quantile u / (μ.quantile u + ν.quantile v)) := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]

/-- **Table 1 Row 5 (`𝔼[Y / (X + Y)]`)**:
`h_g(u) = ∫₀¹ (F₂⁻¹(v) / (F₁⁻¹(u) + F₂⁻¹(v))) dC_{2|1}(v | u)`. -/
theorem bivariateCondIntegrand_div_add_right (μ ν : Measure ℝ) (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν (fun p ↦ p.2 / (p.1 + p.2)) C u =
      condCopulaExpectation C u (fun v ↦ ν.quantile v / (μ.quantile u + ν.quantile v)) := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]

/-- **Table 1 Row 6 (`𝔼|X - Y|`)**:
`h_g(u) = ∫₀¹ |F₁⁻¹(u) - F₂⁻¹(v)| dC_{2|1}(v | u)`. -/
theorem bivariateCondIntegrand_abs_sub (μ ν : Measure ℝ) (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν (fun p ↦ |p.1 - p.2|) C u =
      condCopulaExpectation C u (fun v ↦ |μ.quantile u - ν.quantile v|) := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]

/-- **Table 1 Row 7 (`𝔼|X - Y|^r`)**:
`h_g(u) = ∫₀¹ |F₁⁻¹(u) - F₂⁻¹(v)|^r dC_{2|1}(v | u)`. -/
theorem bivariateCondIntegrand_abs_sub_rpow (μ ν : Measure ℝ) (r : ℝ) (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν (fun p ↦ |p.1 - p.2| ^ r) C u =
      condCopulaExpectation C u (fun v ↦ |μ.quantile u - ν.quantile v| ^ r) := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]

/-! ### 2. Table 2 (`Table-2`, lines 394–503): Probability-Based Statistics -/

/-- **Table 2 Row 1 (`ℙ(X ≤ Y)`)**:
`h_g(u) = 1 - C_{2|1}(F₂(F₁⁻¹(u)) | u)`. -/
theorem bivariateCondIntegrand_prob_le (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (C : Copula) (u : ℝ) (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ if p.1 ≤ p.2 then 1 else 0) C u =
      1 - C.condCdf u (cdf ν (μ.quantile u)) := by
  rw [bivariateCondIntegrand_def]; dsimp only
  have hcongr : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      (if μ.quantile u ≤ ν.quantile (C.condQuantile u t) then (1 : ℝ) else 0) =
      if ¬ (t ≤ C.condCdf u (cdf ν (μ.quantile u))) then (1 : ℝ) else 0 := by
    filter_upwards [ae_le_quantile_condQuantile_iff ν hC_cont (μ.quantile u)] with t hiff ht
    by_cases h : μ.quantile u ≤ ν.quantile (C.condQuantile u t)
    · simp [h, (hiff ht).mp h]
    · simp [h, mt (hiff ht).mpr h]
  rw [integral_congr_ae_Ioo hcongr]
  exact integral_zero_one_ite_not_le ((C.isUnitCdf_condCdf u).mem_Icc _).1
    ((C.isUnitCdf_condCdf u).mem_Icc _).2

/-- **Table 2 Row 2 (`ℙ(X + Y ≤ t)`)**:
`h_g(u) = C_{2|1}(F₂(t - F₁⁻¹(u)) | u)`. -/
theorem bivariateCondIntegrand_prob_add_le (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    (C : Copula) (u t : ℝ) (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ if p.1 + p.2 ≤ t then 1 else 0) C u =
      C.condCdf u (cdf ν (t - μ.quantile u)) := by
  rw [bivariateCondIntegrand_def]; dsimp only
  have hcongr : EqOn
      (fun s ↦ if μ.quantile u + ν.quantile (C.condQuantile u s) ≤ t then (1 : ℝ) else 0)
      (fun s ↦ if s ≤ C.condCdf u (cdf ν (t - μ.quantile u)) then (1 : ℝ) else 0)
      (Set.Ioo 0 1) := by
    intro s hs
    have hw := condQuantile_mem_Ioo_of_continuous hC_cont hs.1 hs.2
    have hiff : μ.quantile u + ν.quantile (C.condQuantile u s) ≤ t ↔
        s ≤ C.condCdf u (cdf ν (t - μ.quantile u)) := by
      rw [← le_sub_iff_add_le', Measure.quantile_le_iff ν hw.1 hw.2, Copula.condQuantile_def,
        unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) hs.1 hs.2.le]
    by_cases h : μ.quantile u + ν.quantile (C.condQuantile u s) ≤ t
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  rw [integral_congr_Ioo hcongr]
  exact integral_zero_one_ite_le ((C.isUnitCdf_condCdf u).mem_Icc _).1
    ((C.isUnitCdf_condCdf u).mem_Icc _).2

/-- **Table 2 Row 3 (`ℙ(X - Y ≤ t)`)**:
`h_g(u) = 1 - C_{2|1}(F₂(F₁⁻¹(u) - t) | u)`. -/
theorem bivariateCondIntegrand_prob_sub_le (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (C : Copula) (u t : ℝ) (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ if p.1 - p.2 ≤ t then 1 else 0) C u =
      1 - C.condCdf u (cdf ν (μ.quantile u - t)) := by
  rw [bivariateCondIntegrand_def]; dsimp only
  have hcongr : ∀ᵐ s ∂volume, s ∈ Set.Ioo (0 : ℝ) 1 →
      (if μ.quantile u - ν.quantile (C.condQuantile u s) ≤ t then (1 : ℝ) else 0) =
      if ¬ (s ≤ C.condCdf u (cdf ν (μ.quantile u - t))) then (1 : ℝ) else 0 := by
    filter_upwards [ae_le_quantile_condQuantile_iff ν hC_cont (μ.quantile u - t)] with s hiff hs
    have hsub : μ.quantile u - ν.quantile (C.condQuantile u s) ≤ t ↔
        μ.quantile u - t ≤ ν.quantile (C.condQuantile u s) := sub_le_comm
    by_cases h : μ.quantile u - ν.quantile (C.condQuantile u s) ≤ t
    · simp [h, (hiff hs).mp (hsub.mp h)]
    · simp [h, mt (hiff hs).mpr (mt hsub.mpr h)]
  rw [integral_congr_ae_Ioo hcongr]
  exact integral_zero_one_ite_not_le ((C.isUnitCdf_condCdf u).mem_Icc _).1
    ((C.isUnitCdf_condCdf u).mem_Icc _).2

/-- **Table 2 Row 4 (`ℙ(X ≤ s, Y ≤ t)`)**:
`h_g(u) = 𝟙_{u ≤ F₁(s)} C_{2|1}(F₂(t) | u)`. -/
theorem bivariateCondIntegrand_prob_le_and_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Copula) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (s t : ℝ)
    (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ if p.1 ≤ s ∧ p.2 ≤ t then 1 else 0) C u =
      (if u ≤ cdf μ s then 1 else 0) * C.condCdf u (cdf ν t) := by
  rw [bivariateCondIntegrand_def]; dsimp only
  have hfactor :
      (fun r : ℝ ↦
        if μ.quantile u ≤ s ∧ ν.quantile (C.condQuantile u r) ≤ t then (1 : ℝ) else 0) =
      fun r ↦ (if u ≤ cdf μ s then (1 : ℝ) else 0) *
        (if ν.quantile (C.condQuantile u r) ≤ t then (1 : ℝ) else 0) := by
    ext r
    have hq : μ.quantile u ≤ s ↔ u ≤ cdf μ s := Measure.quantile_le_iff μ hu.1 hu.2
    by_cases h1 : μ.quantile u ≤ s
    · simp [h1, hq.mp h1]
    · simp [h1, mt hq.mpr h1]
  rw [hfactor, intervalIntegral.integral_const_mul]
  congr 1
  have hcongr : EqOn (fun r ↦ if ν.quantile (C.condQuantile u r) ≤ t then (1 : ℝ) else 0)
      (fun r ↦ if r ≤ C.condCdf u (cdf ν t) then (1 : ℝ) else 0) (Set.Ioo 0 1) := by
    intro r hr
    have hw := condQuantile_mem_Ioo_of_continuous hC_cont hr.1 hr.2
    have hiff : ν.quantile (C.condQuantile u r) ≤ t ↔ r ≤ C.condCdf u (cdf ν t) := by
      rw [Measure.quantile_le_iff ν hw.1 hw.2, Copula.condQuantile_def,
        unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) hr.1 hr.2.le]
    by_cases h : ν.quantile (C.condQuantile u r) ≤ t
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  rw [integral_congr_Ioo hcongr]
  exact integral_zero_one_ite_le ((C.isUnitCdf_condCdf u).mem_Icc _).1
    ((C.isUnitCdf_condCdf u).mem_Icc _).2

/-- **Table 2 Row 5 (`ℙ(XY ≤ t)`)**: for `F₁⁻¹(u) ≠ 0`,
`h_g(u) = 𝟙_{u ≤ F₁(0)} + (1 - 2 𝟙_{u ≤ F₁(0)}) C_{2|1}(F₂(t / F₁⁻¹(u)) | u)`. -/
theorem bivariateCondIntegrand_prob_mul_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (C : Copula) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ)
    (hx0 : μ.quantile u ≠ 0) (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ if p.1 * p.2 ≤ t then 1 else 0) C u =
      (if u ≤ cdf μ 0 then 1 else 0) +
        (1 - 2 * (if u ≤ cdf μ 0 then 1 else 0)) *
          C.condCdf u (cdf ν (t / μ.quantile u)) := by
  rw [bivariateCondIntegrand_def]; dsimp only
  have hq0 : μ.quantile u ≤ 0 ↔ u ≤ cdf μ 0 := Measure.quantile_le_iff μ hu.1 hu.2
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · have hu0 : u ≤ cdf μ 0 := hq0.mp hx_neg.le
    simp only [hu0, ↓reduceIte]
    have hcongr : ∀ᵐ s ∂volume, s ∈ Set.Ioo (0 : ℝ) 1 →
        (if μ.quantile u * ν.quantile (C.condQuantile u s) ≤ t then (1 : ℝ) else 0) =
        if ¬ (s ≤ C.condCdf u (cdf ν (t / μ.quantile u))) then (1 : ℝ) else 0 := by
      filter_upwards [ae_le_quantile_condQuantile_iff ν hC_cont (t / μ.quantile u)] with s hiff hs
      have hmul : μ.quantile u * ν.quantile (C.condQuantile u s) ≤ t ↔
          t / μ.quantile u ≤ ν.quantile (C.condQuantile u s) := by
        rw [mul_comm, ← div_le_iff_of_neg hx_neg]
      by_cases h : μ.quantile u * ν.quantile (C.condQuantile u s) ≤ t
      · simp [h, (hiff hs).mp (hmul.mp h)]
      · simp [h, mt (hiff hs).mpr (mt hmul.mpr h)]
    rw [integral_congr_ae_Ioo hcongr,
      integral_zero_one_ite_not_le ((C.isUnitCdf_condCdf u).mem_Icc _).1
        ((C.isUnitCdf_condCdf u).mem_Icc _).2]
    ring
  · have hu0 : ¬ (u ≤ cdf μ 0) := mt hq0.mpr (not_le.mpr hx_pos)
    simp only [hu0, ↓reduceIte]
    have hcongr : EqOn
        (fun s ↦ if μ.quantile u * ν.quantile (C.condQuantile u s) ≤ t then (1 : ℝ) else 0)
        (fun s ↦ if s ≤ C.condCdf u (cdf ν (t / μ.quantile u)) then (1 : ℝ) else 0)
        (Set.Ioo 0 1) := by
      intro s hs
      have hw := condQuantile_mem_Ioo_of_continuous hC_cont hs.1 hs.2
      have hiff : μ.quantile u * ν.quantile (C.condQuantile u s) ≤ t ↔
          s ≤ C.condCdf u (cdf ν (t / μ.quantile u)) := by
        rw [mul_comm, ← le_div_iff₀ hx_pos, Measure.quantile_le_iff ν hw.1 hw.2,
          Copula.condQuantile_def,
          unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) hs.1 hs.2.le]
      by_cases h : μ.quantile u * ν.quantile (C.condQuantile u s) ≤ t
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    rw [integral_congr_Ioo hcongr,
      integral_zero_one_ite_le ((C.isUnitCdf_condCdf u).mem_Icc _).1
        ((C.isUnitCdf_condCdf u).mem_Icc _).2]
    ring

/-- **Table 2 Row 6 (`ℙ(X / Y ≤ t)`, corrected formula)**: for `Y > 0` (`0 < ν.quantile w` for
`w ∈ (0, 1)`) and `t ≠ 0`,
`h_g(u) = 𝟙_{0 < t} + (1 - 2 𝟙_{0 < t}) C_{2|1}(F₂(F₁⁻¹(u) / t) | u)`
(which equals `1 - C_{2|1}(F₂(F₁⁻¹(u) / t) | u)` for `t > 0`, correcting the inverted complement
in Table 2 Row 6 of `arXiv:2607.26256`). -/
theorem bivariateCondIntegrand_prob_div_le (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (C : Copula) (u t : ℝ) (ht : t ≠ 0)
    (hν_pos : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < ν.quantile w)
    (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ if p.1 / p.2 ≤ t then 1 else 0) C u =
      (if 0 < t then 1 else 0) +
        (1 - 2 * (if 0 < t then 1 else 0)) *
          C.condCdf u (cdf ν (μ.quantile u / t)) := by
  rw [bivariateCondIntegrand_def]; dsimp only
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have ht0 : ¬ (0 < t) := not_lt.mpr ht_neg.le
    simp only [ht0, ↓reduceIte]
    have hcongr : EqOn
        (fun s ↦ if μ.quantile u / ν.quantile (C.condQuantile u s) ≤ t then (1 : ℝ) else 0)
        (fun s ↦ if s ≤ C.condCdf u (cdf ν (μ.quantile u / t)) then (1 : ℝ) else 0)
        (Set.Ioo 0 1) := by
      intro s hs
      have hw := condQuantile_mem_Ioo_of_continuous hC_cont hs.1 hs.2
      have hy_pos : 0 < ν.quantile (C.condQuantile u s) := hν_pos _ hw
      have hiff : μ.quantile u / ν.quantile (C.condQuantile u s) ≤ t ↔
          s ≤ C.condCdf u (cdf ν (μ.quantile u / t)) := by
        rw [div_le_iff₀ hy_pos, mul_comm t _, ← le_div_iff_of_neg ht_neg,
          Measure.quantile_le_iff ν hw.1 hw.2, Copula.condQuantile_def,
          unitQuantile_le_iff_of_real (C.isUnitCdf_condCdf u) hs.1 hs.2.le]
      by_cases h : μ.quantile u / ν.quantile (C.condQuantile u s) ≤ t
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    rw [integral_congr_Ioo hcongr,
      integral_zero_one_ite_le ((C.isUnitCdf_condCdf u).mem_Icc _).1
        ((C.isUnitCdf_condCdf u).mem_Icc _).2]
    ring
  · simp only [ht_pos, ↓reduceIte]
    have hcongr : ∀ᵐ s ∂volume, s ∈ Set.Ioo (0 : ℝ) 1 →
        (if μ.quantile u / ν.quantile (C.condQuantile u s) ≤ t then (1 : ℝ) else 0) =
        if ¬ (s ≤ C.condCdf u (cdf ν (μ.quantile u / t))) then (1 : ℝ) else 0 := by
      filter_upwards [ae_le_quantile_condQuantile_iff ν hC_cont (μ.quantile u / t)] with s hiff hs
      have hw := condQuantile_mem_Ioo_of_continuous hC_cont hs.1 hs.2
      have hy_pos : 0 < ν.quantile (C.condQuantile u s) := hν_pos _ hw
      have hdiv : μ.quantile u / ν.quantile (C.condQuantile u s) ≤ t ↔
          μ.quantile u / t ≤ ν.quantile (C.condQuantile u s) := by
        rw [div_le_iff₀ hy_pos, mul_comm t _, ← div_le_iff₀ ht_pos]
      by_cases h : μ.quantile u / ν.quantile (C.condQuantile u s) ≤ t
      · simp [h, (hiff hs).mp (hdiv.mp h)]
      · simp [h, mt (hiff hs).mpr (mt hdiv.mpr h)]
    rw [integral_congr_ae_Ioo hcongr,
      integral_zero_one_ite_not_le ((C.isUnitCdf_condCdf u).mem_Icc _).1
        ((C.isUnitCdf_condCdf u).mem_Icc _).2]
    ring

/-- Survival quantile function `\overline{F}⁻¹(u) = F⁻¹(1 - u)`. -/
def survivalQuantile (μ : Measure ℝ) (u : ℝ) : ℝ := μ.quantile (1 - u)

/-- Definitional unfolding of `survivalQuantile`. -/
theorem survivalQuantile_def (μ : Measure ℝ) (u : ℝ) :
    survivalQuantile μ u = μ.quantile (1 - u) := (rfl)

/-- **Table 2 Row 7 (`ℙ(X / (X + Y) ≤ t)`)**: for `X > 0`, `Y > 0`, and `0 < t`,
`h_g(u) = 1 - C_{2|1}(F₂(((1 - t) / t) F₁⁻¹(u)) | u)`. -/
theorem bivariateCondIntegrand_prob_div_add_le (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (C : Copula) (u t : ℝ) (hx : 0 < μ.quantile u)
    (hν_pos : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < ν.quantile w)
    (ht0 : 0 < t) (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ if p.1 / (p.1 + p.2) ≤ t then 1 else 0) C u =
      1 - C.condCdf u (cdf ν ((1 - t) / t * μ.quantile u)) := by
  rw [bivariateCondIntegrand_def]; dsimp only
  have hcongr : ∀ᵐ s ∂volume, s ∈ Set.Ioo (0 : ℝ) 1 →
      (if μ.quantile u / (μ.quantile u + ν.quantile (C.condQuantile u s)) ≤ t then (1 : ℝ) else 0) =
      if ¬ (s ≤ C.condCdf u (cdf ν ((1 - t) / t * μ.quantile u))) then (1 : ℝ) else 0 := by
    filter_upwards [ae_le_quantile_condQuantile_iff ν hC_cont ((1 - t) / t * μ.quantile u)]
      with s hiff hs
    have hw := condQuantile_mem_Ioo_of_continuous hC_cont hs.1 hs.2
    have hy_pos : 0 < ν.quantile (C.condQuantile u s) := hν_pos _ hw
    have hdiv : μ.quantile u / (μ.quantile u + ν.quantile (C.condQuantile u s)) ≤ t ↔
        (1 - t) / t * μ.quantile u ≤ ν.quantile (C.condQuantile u s) := by
      have hsum_pos : 0 < μ.quantile u + ν.quantile (C.condQuantile u s) := add_pos hx hy_pos
      rw [div_le_iff₀ hsum_pos, div_mul_eq_mul_div, div_le_iff₀ ht0]
      constructor <;> intro h <;> linarith
    by_cases h : μ.quantile u / (μ.quantile u + ν.quantile (C.condQuantile u s)) ≤ t
    · simp [h, (hiff hs).mp (hdiv.mp h)]
    · simp [h, mt (hiff hs).mpr (mt hdiv.mpr h)]
  rw [integral_congr_ae_Ioo hcongr]
  exact integral_zero_one_ite_not_le ((C.isUnitCdf_condCdf u).mem_Icc _).1
    ((C.isUnitCdf_condCdf u).mem_Icc _).2

/-- **Table 2 Row 7 (`ℙ(X / (X + Y) ≤ t)`) in survival-copula / survival-marginal form**:
when `C.survival.condCdf (1 - u)` agrees with `1 - C.condCdf u (1 - ·)`,
`h_g(u) = \overline{C}_{2|1}(\overline{F}₂(((1 - t) / t) \overline{F}₁⁻¹(1 - u)) | 1 - u)`. -/
theorem bivariateCondIntegrand_prob_div_add_le_survival (μ ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (C : Copula) (u t : ℝ) (hx : 0 < μ.quantile u)
    (hν_pos : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < ν.quantile w)
    (ht0 : 0 < t) (hC_cont : Continuous (C.condCdf u))
    (hC_surv : ∀ y : ℝ,
      C.survival.condCdf (1 - u) (survivalFun ν y) = 1 - C.condCdf u (cdf ν y)) :
    bivariateCondIntegrand μ ν (fun p ↦ if p.1 / (p.1 + p.2) ≤ t then 1 else 0) C u =
      C.survival.condCdf (1 - u)
        (survivalFun ν ((1 - t) / t * survivalQuantile μ (1 - u))) := by
  have hsq : survivalQuantile μ (1 - u) = μ.quantile u := by
    simp [survivalQuantile_def]
  rw [hsq, hC_surv,
    bivariateCondIntegrand_prob_div_add_le μ ν C u t hx hν_pos ht0 hC_cont]

/-! ### 3. Table 3 (`Table-3`, lines 508–592): Dependence and Inequality Measures -/

/-- **Table 3 Row 1 (Spearman's `ρ_s`)**:
`h_g(u) = 12 u ∫₀¹ v dC_{2|1}(v | u) - 3`. -/
theorem bivariateCondIntegrand_spearmanRho (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (C : Copula) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ 12 * cdf μ p.1 * cdf ν p.2 - 3) C u =
      12 * u * condCopulaExpectation C u id - 3 := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]; dsimp only
  have hcongr : EqOn
      (fun t ↦ 12 * cdf μ (μ.quantile u) * cdf ν (ν.quantile (C.condQuantile u t)) - 3)
      (fun t ↦ 12 * u * C.condQuantile u t - 3) (Set.Ioo 0 1) := by
    intro t ht; dsimp only
    have hw := condQuantile_mem_Ioo_of_continuous hC_cont ht.1 ht.2
    rw [Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2,
      Measure.cdf_quantile_of_noAtoms ν hw.1 hw.2]
  rw [integral_congr_Ioo hcongr,
    intervalIntegral.integral_sub ((intervalIntegrable_condQuantile C u).const_mul (12 * u))
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul]
  simp

/-- **Table 3 Row 2 (Kendall's `τ`)**:
`h_g(u) = 4 ∫₀¹ C(u, v) dC_{2|1}(v | u) - 1`. -/
theorem bivariateCondIntegrand_kendallTau (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (C : Copula) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ 4 * C.cdf (cdf μ p.1) (cdf ν p.2) - 1) C u =
      4 * condCopulaExpectation C u (fun v ↦ C.cdf u v) - 1 := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]; dsimp only
  have hcongr : EqOn
      (fun t ↦ 4 * C.cdf (cdf μ (μ.quantile u)) (cdf ν (ν.quantile (C.condQuantile u t))) - 1)
      (fun t ↦ 4 * C.cdf u (C.condQuantile u t) - 1) (Set.Ioo 0 1) := by
    intro t ht; dsimp only
    have hw := condQuantile_mem_Ioo_of_continuous hC_cont ht.1 ht.2
    rw [Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2,
      Measure.cdf_quantile_of_noAtoms ν hw.1 hw.2]
  have hint : IntervalIntegrable (fun t ↦ C.cdf u (C.condQuantile u t)) volume 0 1 := by
    refine intervalIntegrable_of_bounded
      ((C.continuous_uncurry_cdf.comp (continuous_const.prodMk continuous_id)).measurable.comp
        (C.measurable_condQuantile.comp (measurable_const.prodMk measurable_id))) 1 fun t ↦ ?_
    have h0 := C.nonneg
      (Set.projIcc 0 1 zero_le_one u) (Set.projIcc 0 1 zero_le_one (C.condQuantile u t))
    rw [C.cdf_def, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, C.le_one _ _⟩
  rw [integral_congr_Ioo hcongr,
    intervalIntegral.integral_sub (hint.const_mul 4) intervalIntegrable_const,
    intervalIntegral.integral_const_mul]
  simp

/-- **Table 3 Row 3 (`Cov(X, F₂(Y))`)**:
`h_g(u) = F₁⁻¹(u) ∫₀¹ v dC_{2|1}(v | u) - (1 / 2) ∫₀¹ F₁⁻¹(v) dv`. -/
theorem bivariateCondIntegrand_cov_cdf (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (C : Copula) (u : ℝ) (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν (fun p ↦ p.1 * cdf ν p.2 - (∫ x, x ∂μ) / 2) C u =
      μ.quantile u * condCopulaExpectation C u id -
        (∫ v in (0 : ℝ)..1, μ.quantile v) / 2 := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]; dsimp only
  have hcongr : EqOn
      (fun t ↦ μ.quantile u * cdf ν (ν.quantile (C.condQuantile u t)) - (∫ x, x ∂μ) / 2)
      (fun t ↦ μ.quantile u * C.condQuantile u t - (∫ x, x ∂μ) / 2) (Set.Ioo 0 1) := by
    intro t ht; dsimp only
    have hw := condQuantile_mem_Ioo_of_continuous hC_cont ht.1 ht.2
    rw [Measure.cdf_quantile_of_noAtoms ν hw.1 hw.2]
  rw [integral_congr_Ioo hcongr,
    intervalIntegral.integral_sub ((intervalIntegrable_condQuantile C u).const_mul (μ.quantile u))
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul]
  simp [integral_quantile_zero_one]

/-- Denominator `Cov(X, F₁(X)) = ∫₀¹ u F₁⁻¹(u) du - (1 / 2) ∫₀¹ F₁⁻¹(v) dv` of Gini correlation
`Γ_{X, Y}` in Table 3 Row 4. -/
def giniCovariance (μ : Measure ℝ) : ℝ :=
  (∫ w in (0 : ℝ)..1, w * μ.quantile w) - (∫ v in (0 : ℝ)..1, μ.quantile v) / 2

/-- Definitional unfolding of `giniCovariance`. -/
theorem giniCovariance_def (μ : Measure ℝ) :
    giniCovariance μ =
      (∫ w in (0 : ℝ)..1, w * μ.quantile w) - (∫ v in (0 : ℝ)..1, μ.quantile v) / 2 := (rfl)

/-- **Table 3 Row 4 (Gini correlation `Γ_{X, Y}`)**:
`h_g(u) = (F₁⁻¹(u) ∫₀¹ v dC_{2|1}(v | u) - (1 / 2) ∫₀¹ F₁⁻¹(v) dv) / giniCovariance μ`. -/
theorem bivariateCondIntegrand_giniCorrelation (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (C : Copula) (u : ℝ) (hC_cont : Continuous (C.condCdf u)) :
    bivariateCondIntegrand μ ν
        (fun p ↦ (p.1 * cdf ν p.2 - (∫ x, x ∂μ) / 2) / giniCovariance μ) C u =
      (μ.quantile u * condCopulaExpectation C u id -
        (∫ v in (0 : ℝ)..1, μ.quantile v) / 2) / giniCovariance μ := by
  have h0 := bivariateCondIntegrand_cov_cdf μ ν C u hC_cont
  rw [bivariateCondIntegrand_def] at h0 ⊢
  rw [intervalIntegral.integral_div, h0]

/-- **Table 3 Row 5 (Bivariate Gini index `G(X, Y)`)**:
`h_g(u) = (∫₀¹ |F₁⁻¹(u) - F₂⁻¹(v)| dC_{2|1}(v | u)) / (∫₀¹ F₁⁻¹(v) dv + ∫₀¹ F₂⁻¹(v) dv)`. -/
theorem bivariateCondIntegrand_bivariateGini (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν
        (fun p ↦ |p.1 - p.2| / ((∫ x, x ∂μ) + (∫ y, y ∂ν))) C u =
      condCopulaExpectation C u (fun v ↦ |μ.quantile u - ν.quantile v|) /
        ((∫ v in (0 : ℝ)..1, μ.quantile v) + (∫ v in (0 : ℝ)..1, ν.quantile v)) := by
  rw [bivariateCondIntegrand_def, intervalIntegral.integral_div, condCopulaExpectation_def,
    integral_quantile_zero_one μ, integral_quantile_zero_one ν]

/-! ### 4. Tail-Dependence Remark (lines 594–616) -/

/-- **Tail-dependence Remark (lower tail quotient, lines 609–615)**: for `q ∈ [0, 1]`,
`C.lowerTailQuotient q = (∫ u in (0 : ℝ)..q, C.condCdf u q) / q`. -/
theorem lowerTailQuotient_eq_integral_condCdf (C : Copula) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    C.lowerTailQuotient q = (∫ u in (0 : ℝ)..q, C.condCdf u q) / q := by
  rw [Copula.lowerTailQuotient_def, C.isCopulaKernel_condCdf.integral_eq hq hq]

/-- **Tail-dependence Remark (upper tail quotient, lines 600–606)**: for `q ∈ [0, 1]`,
`C.upperTailQuotient q = (1 - 2 q + ∫ u in (0 : ℝ)..q, C.condCdf u q) / (1 - q)`. -/
theorem upperTailQuotient_eq_integral_condCdf (C : Copula) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    C.upperTailQuotient q = (1 - 2 * q + ∫ u in (0 : ℝ)..q, C.condCdf u q) / (1 - q) := by
  rw [Copula.upperTailQuotient_def, C.isCopulaKernel_condCdf.integral_eq hq hq]

/-- Characterization of the lower tail dependence coefficient `λ_L` via `C.condCdf`
(lines 609–615). -/
theorem hasLowerTailDep_iff_tendsto_integral_condCdf (C : Copula) (c : ℝ) :
    C.HasLowerTailDep c ↔
      Tendsto (fun q : ℝ ↦ (∫ u in (0 : ℝ)..q, C.condCdf u q) / q)
        (𝓝[Set.Ioo 0 1] 0) (𝓝 c) := by
  rw [Copula.hasLowerTailDep_iff]
  refine tendsto_congr' (eventually_nhdsWithin_of_forall fun q hq ↦ ?_)
  exact lowerTailQuotient_eq_integral_condCdf C ⟨hq.1.le, hq.2.le⟩

/-- Characterization of the upper tail dependence coefficient `λ_U` via `C.condCdf`
(lines 600–606). -/
theorem hasUpperTailDep_iff_tendsto_integral_condCdf (C : Copula) (c : ℝ) :
    C.HasUpperTailDep c ↔
      Tendsto (fun q : ℝ ↦ (1 - 2 * q + ∫ u in (0 : ℝ)..q, C.condCdf u q) / (1 - q))
        (𝓝[Set.Ioo 0 1] 1) (𝓝 c) := by
  rw [Copula.hasUpperTailDep_iff]
  refine tendsto_congr' (eventually_nhdsWithin_of_forall fun q hq ↦ ?_)
  exact upperTailQuotient_eq_integral_condCdf C ⟨hq.1.le, hq.2.le⟩

/-! ### 5. Table 4 (`Table-4`, lines 620–685): Entropy and Information Measures -/

/-- **Table 4 Row 1 (Shannon entropy `H(X)`)**:
`h_g(u) = -log(f₁(F₁⁻¹(u)))`. -/
theorem bivariateCondIntegrand_shannonEntropy (μ ν : Measure ℝ) (f₁ : ℝ → ℝ)
    (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν (fun p ↦ -Real.log (f₁ p.1)) C u =
      -Real.log (f₁ (μ.quantile u)) := by
  rw [bivariateCondIntegrand_def]; dsimp only
  rw [intervalIntegral.integral_const]
  simp

/-- **Table 4 Row 2 (Joint Shannon entropy `H(X, Y)`)**:
`h_g(u) = -∫₀¹ log(f_{XY}(F₁⁻¹(u), F₂⁻¹(v))) dC_{2|1}(v | u)`. -/
theorem bivariateCondIntegrand_jointShannonEntropy (μ ν : Measure ℝ) (fXY : ℝ × ℝ → ℝ)
    (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν (fun p ↦ -Real.log (fXY p)) C u =
      -condCopulaExpectation C u (fun v ↦ Real.log (fXY (μ.quantile u, ν.quantile v))) := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def, intervalIntegral.integral_neg]

/-- **Table 4 Row 3 (Mutual information `I(X, Y)`)**:
`h_g(u) = ∫₀¹ log(f_{XY}(F₁⁻¹(u), F₂⁻¹(v)) / (f₁(F₁⁻¹(u)) f₂(F₂⁻¹(v)))) dC_{2|1}(v | u)`. -/
theorem bivariateCondIntegrand_mutualInformation (μ ν : Measure ℝ) (f₁ f₂ : ℝ → ℝ)
    (fXY : ℝ × ℝ → ℝ) (C : Copula) (u : ℝ) :
    bivariateCondIntegrand μ ν (fun p ↦ Real.log (fXY p / (f₁ p.1 * f₂ p.2))) C u =
      condCopulaExpectation C u
        (fun v ↦ Real.log (fXY (μ.quantile u, ν.quantile v) /
          (f₁ (μ.quantile u) * f₂ (ν.quantile v)))) := by
  rw [bivariateCondIntegrand_def, condCopulaExpectation_def]

/-! ### 6. Table 5 (`Table-5`, lines 692–807): Trivariate Statistical Functionals -/

/-- The regular conditional copula distribution `C_{3|12}(· | u, v)` of the third coordinate
given the first two coordinates `(u, v)` under `C.measure`. -/
def trivariateCondLaw (C : MultivariateCopula 3) (u v : ℝ) : Measure ℝ :=
  condDistrib (fun x : Fin 3 → ℝ ↦ x (Fin.last 2))
    (fun x : Fin 3 → ℝ ↦ Fin.init x) C.measure ![u, v]

/-- Definitional unfolding of `trivariateCondLaw`. -/
theorem trivariateCondLaw_def (C : MultivariateCopula 3) (u v : ℝ) :
    trivariateCondLaw C u v =
      condDistrib (fun x : Fin 3 → ℝ ↦ x (Fin.last 2))
        (fun x : Fin 3 → ℝ ↦ Fin.init x) C.measure ![u, v] := (rfl)

private lemma trivariateCondIntegrand_eq (μ : Fin 3 → Measure ℝ) (g : (Fin 3 → ℝ) → ℝ)
    (C : MultivariateCopula 3) (u v : ℝ) :
    multivariateCondIntegrand μ g C ![u, v] =
      ∫ w, g ![(μ 0).quantile u, (μ 1).quantile v, (μ 2).quantile w]
        ∂(trivariateCondLaw C u v) := by
  rw [multivariateCondIntegrand_def, ← trivariateCondLaw_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  refine congrArg g (funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- **Table 5 Row 1 (Expected maximum `max{x, y, z}`)**:
`h_g(u, v) = 𝔼_{C_{3|12}}[max{F₁⁻¹(u), F₂⁻¹(v), Q(u, v)}]`. -/
theorem trivariateCondIntegrand_max (μ : Fin 3 → Measure ℝ) (C : MultivariateCopula 3)
    (u v : ℝ) :
    multivariateCondIntegrand μ (fun x ↦ max (x 0) (max (x 1) (x 2))) C ![u, v] =
      ∫ w, max ((μ 0).quantile u) (max ((μ 1).quantile v) ((μ 2).quantile w))
        ∂(trivariateCondLaw C u v) := by
  rw [trivariateCondIntegrand_eq]
  simp

/-- **Table 5 Row 2 (Expected minimum `min{x, y, z}`)**:
`h_g(u, v) = 𝔼_{C_{3|12}}[min{F₁⁻¹(u), F₂⁻¹(v), Q(u, v)}]`. -/
theorem trivariateCondIntegrand_min (μ : Fin 3 → Measure ℝ) (C : MultivariateCopula 3)
    (u v : ℝ) :
    multivariateCondIntegrand μ (fun x ↦ min (x 0) (min (x 1) (x 2))) C ![u, v] =
      ∫ w, min ((μ 0).quantile u) (min ((μ 1).quantile v) ((μ 2).quantile w))
        ∂(trivariateCondLaw C u v) := by
  rw [trivariateCondIntegrand_eq]
  simp

/-- **Table 5 Row 3 (Expected range `max{x, y, z} - min{x, y, z}`)**:
`h_g(u, v) = 𝔼_{C_{3|12}}[max{·} - min{·}]`. -/
theorem trivariateCondIntegrand_range (μ : Fin 3 → Measure ℝ) (C : MultivariateCopula 3)
    (u v : ℝ) :
    multivariateCondIntegrand μ
        (fun x ↦ max (x 0) (max (x 1) (x 2)) - min (x 0) (min (x 1) (x 2))) C ![u, v] =
      ∫ w, (max ((μ 0).quantile u) (max ((μ 1).quantile v) ((μ 2).quantile w)) -
        min ((μ 0).quantile u) (min ((μ 1).quantile v) ((μ 2).quantile w)))
        ∂(trivariateCondLaw C u v) := by
  rw [trivariateCondIntegrand_eq]
  simp

/-- **Table 5 Row 4 (Pairwise absolute difference `|x - y| + |x - z| + |y - z|`)**:
`h_g(u, v) = 𝔼_{C_{3|12}}[|F₁⁻¹(u) - F₂⁻¹(v)| + |F₁⁻¹(u) - Q| + |F₂⁻¹(v) - Q|]`. -/
theorem trivariateCondIntegrand_pairwise_abs_diff (μ : Fin 3 → Measure ℝ)
    (C : MultivariateCopula 3) (u v : ℝ) :
    multivariateCondIntegrand μ (fun x ↦ |x 0 - x 1| + |x 0 - x 2| + |x 1 - x 2|) C ![u, v] =
      ∫ w, (|(μ 0).quantile u - (μ 1).quantile v| +
        |(μ 0).quantile u - (μ 2).quantile w| +
        |(μ 1).quantile v - (μ 2).quantile w|) ∂(trivariateCondLaw C u v) := by
  rw [trivariateCondIntegrand_eq]
  simp

/-- **Table 5 Row 5 (Ordering probability `𝟙_{x < y < z}`)**:
`h_g(u, v) = 𝟙_{F₁⁻¹(u) < F₂⁻¹(v)} ℙ_{C_{3|12}}(Q(u, v) > F₂⁻¹(v))`. -/
theorem trivariateCondIntegrand_ordering_prob (μ : Fin 3 → Measure ℝ)
    (C : MultivariateCopula 3) (u v : ℝ) :
    multivariateCondIntegrand μ (fun x ↦ if x 0 < x 1 ∧ x 1 < x 2 then 1 else 0) C ![u, v] =
      (if (μ 0).quantile u < (μ 1).quantile v then 1 else 0) *
        (trivariateCondLaw C u v).real {w : ℝ | (μ 1).quantile v < (μ 2).quantile w} := by
  rw [trivariateCondIntegrand_eq]
  have hfactor : (fun w : ℝ ↦
      if (![(μ 0).quantile u, (μ 1).quantile v, (μ 2).quantile w] : Fin 3 → ℝ) 0 <
          (![(μ 0).quantile u, (μ 1).quantile v, (μ 2).quantile w] : Fin 3 → ℝ) 1 ∧
        (![(μ 0).quantile u, (μ 1).quantile v, (μ 2).quantile w] : Fin 3 → ℝ) 1 <
          (![(μ 0).quantile u, (μ 1).quantile v, (μ 2).quantile w] : Fin 3 → ℝ) 2
      then (1 : ℝ) else 0) =
      fun w ↦ (if (μ 0).quantile u < (μ 1).quantile v then (1 : ℝ) else 0) *
        ({w' : ℝ | (μ 1).quantile v < (μ 2).quantile w'}.indicator (fun _ ↦ (1 : ℝ)) w) := by
    ext w
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Set.indicator, Set.mem_ofPred_eq]
    by_cases h1 : (μ 0).quantile u < (μ 1).quantile v <;>
      by_cases h2 : (μ 1).quantile v < (μ 2).quantile w <;> simp [h1, h2]
  have hmeas : MeasurableSet {w : ℝ | (μ 1).quantile v < (μ 2).quantile w} :=
    measurableSet_lt measurable_const (Measure.measurable_quantile (μ 2))
  rw [hfactor, integral_const_mul, MeasureTheory.integral_indicator_const (1 : ℝ) hmeas,
    smul_eq_mul, mul_one]

/-- **Table 5 Row 6 (Expected product `x y z`)**:
`h_g(u, v) = F₁⁻¹(u) F₂⁻¹(v) 𝔼_{C_{3|12}}[Q(u, v)]`. -/
theorem trivariateCondIntegrand_prod (μ : Fin 3 → Measure ℝ) (C : MultivariateCopula 3)
    (u v : ℝ) :
    multivariateCondIntegrand μ (fun x ↦ x 0 * x 1 * x 2) C ![u, v] =
      (μ 0).quantile u * (μ 1).quantile v *
        ∫ w, (μ 2).quantile w ∂(trivariateCondLaw C u v) := by
  rw [trivariateCondIntegrand_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact integral_const_mul _ _

/-- **Table 5 Row 7 (Expected `L_p` norm `(x^p + y^p + z^p)^{1/p}`)**:
`h_g(u, v) = 𝔼_{C_{3|12}}[{(F₁⁻¹(u))^p + (F₂⁻¹(v))^p + Q(u, v)^p}^{1/p}]`. -/
theorem trivariateCondIntegrand_lp_norm (μ : Fin 3 → Measure ℝ) (p : ℝ)
    (C : MultivariateCopula 3) (u v : ℝ) :
    multivariateCondIntegrand μ (fun x ↦ (x 0 ^ p + x 1 ^ p + x 2 ^ p) ^ (1 / p)) C ![u, v] =
      ∫ w, (((μ 0).quantile u) ^ p + ((μ 1).quantile v) ^ p + ((μ 2).quantile w) ^ p) ^ (1 / p)
        ∂(trivariateCondLaw C u v) := by
  rw [trivariateCondIntegrand_eq]
  simp

end Papers.arxiv_2607_26256
